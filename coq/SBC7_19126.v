(* SBC7_19126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19126_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0LD_0RC---_1LA1RG_1RE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19126_01 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE1LD_0RD0LE_1LA1RG_1RE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G F [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19126_02 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RA0LD_1LE---_1LF0LF_0LC0RG_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0LA0RD_1RE---_1RF0RF_0RC0LG_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19126_03 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RA1LD_1LE1LG_0LB0LD_0LC1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0LA1RD_1RE1RG_0RB0RD_0RC1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19126_04 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RA1LD_1RE1LG_0LD0LF_0LC1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0LA1RD_1LE1RG_0RD0RF_0RC1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19126_05 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RD0LC_0LE1LD_1LA1RG_1RE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_19126_06 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RG0LD_0LE1LC_1LA0LC_1RD1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0LG0RD_0RE1RC_1RA0RC_1LD1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [1] [1;0;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19126_07 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LB1LD_1LE1RC_1LF0LB_1RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RB1RD_1RE1LC_1RF0RB_1LG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19126_08 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE0LD_0LC---_1LA0LA_0RA0RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RE0RD_0RC---_1RA0RA_0LA0LG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19126_09 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE0LD_0LC0LG_1LA0LA_0RA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RE0RD_0RC0RG_1RA0RA_0LA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19126_10 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE0LD_0LC1LA_1LA0LG_0RA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RE0RD_0RC1RA_1RA0RG_0LA0LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19126_11 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE0LD_0LC1LG_1LA0LA_0RA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RE0RD_0RC1RG_1RA0RA_0LA0LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19126_12 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE0LD_0LC1LG_1LA0LG_0RA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RE0RD_0RC1RG_1RA0RG_0LA0LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_19126_13 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE0RD_1RE1LB_1RA0LD_---0RG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RE0LD_1LE1RB_1LA0RD_---0LG_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19126_14 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE1LD_0LC0LG_1RA0LB_0LG0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RE1RD_0RC0RG_1LA0RB_0RG0LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
