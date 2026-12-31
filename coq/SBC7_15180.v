(* SBC7_15180.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15180) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15180_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0RD_0RE0LE_1LC1RF_0RC1RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15180_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA1LD_0LE---_0LB1RF_1LA0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RA1RD_0RE---_0RB1LF_1RA0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15180_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA1LD_0LE---_0LB1RF_1LF0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RA1RD_0RE---_0RB1LF_1RF0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15180_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA1LD_0RE---_0LF0RC_0RB0LC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RA1RD_0LE---_0RF0LC_0LB0RC_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_15180_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_15180_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE1LG_1RF0RA_0LE0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE1RG_1LF0LA_0RE0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_15180_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_1LA0LE_0RA1RF_0LC0RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_15180_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_1LA1RB_1LG1RF_0LC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15180_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1RB0LC_1LF1RA_0RE0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15180_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_1LA---_1LF0RF_1LA1RG_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE0RD_1RA---_1RF0LF_1RA1LG_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_15180_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_1RA0LF_0LC0RB_1LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE0RD_1LA0RF_0RC0LB_1RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15180_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE1RD_0RA0RE_0LF---_1RG0LG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15180_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LF0LD_1RE1LC_1RF1RA_0LD1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15180_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LG0LD_1LA1LA_0RF---_0RA1RC_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RG0RD_1RA1RA_0LF---_0LA1LC_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15180_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LG0LD_1LA1LA_0RF---_1RA1RC_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RG0RD_1RA1RA_0LF---_1LA1LC_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
