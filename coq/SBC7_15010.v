(* SBC7_15010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15010) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_15010_00 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LE_0RC0RB_1LF0LG_1RA0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_15010_01 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0RE_0LE1RA_1RF0LF_0LB0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F B [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15010_02 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1RA_0LE1LB_1RF1LD_0LD---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15010_03 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LB_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15010_04 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LD_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15010_05 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LF_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15010_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD1RD_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15010_07 : ~halts (TM_from_str "1RB0RF_1LB0LC_0LD1RD_1RE1RF_0RA0LE_1LG---_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15010_08 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE0RE_0LF0LG_1RC0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE0LE_0RF0RG_1LC0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15010_09 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE0RE_0LF1LG_1RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE0LE_0RF1RG_1LG0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15010_10 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LG_1LE0RE_0LF0RG_1RC0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RG_1RE0LE_0RF0LG_1LC0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15010_11 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LG_1LE0RE_0LF1LC_1RC0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RG_1RE0LE_0RF1RC_1LC0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15010_12 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LG_1LE0RE_0LF1RC_1RC0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RG_1RE0LE_0RF1LC_1LC0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011101 d1=011110 d1a=- *)
Lemma sbc7_15010_13 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD1LC_0LE0LE_1LF0LA_1RE1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_1RD1RC_0RE0RE_1RF0RA_1LE1LG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;1;1;1;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15010_14 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LA_0RE1LA_0LA1RC_0LE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
