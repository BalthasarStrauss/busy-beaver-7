(* SBC7_15166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_15166_00 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LD0RD_1RG1LE_0LF0LC_0RB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_15166_01 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LD1RB_1RG1LE_0LF0LC_0RB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15166_02 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LF0RB_1RE1LD_0RC0RB_0LD1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15166_03 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RA0LD_1LE1RC_1LF0LF_0LC0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_0LA0RD_1RE1LC_1RF0RF_0RC0LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15166_04 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RD1RB_1LA1LE_1RF0LB_1RA1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15166_05 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RF1LA_1RC0RE_0LF---_1LG1RD_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15166_06 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RG1LA_0LA1LE_1RF0LF_0LC1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_0LG1RA_0RA1RE_1LF0RF_0RC1LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15166_07 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LE0LD_1LC1RF_1RF0RD_0RC0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15166_08 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RA0LD_0LE1RF_0LF1RB_0RB1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15166_09 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RA0LD_1LE1RE_0RF0RF_1LC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15166_10 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RA1LA_---0LE_0RF0LB_1LB1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_1LA1RA_---0RE_0LF0RB_1RB1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15166_11 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0LG_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15166_12 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0LG_1RA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15166_13 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0LG_1RA1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15166_14 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0RF_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
