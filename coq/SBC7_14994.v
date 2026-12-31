(* SBC7_14994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14994_00 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1LF_0LE0RA_1LB0LE_1RD---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1RF_0RE0LA_1RB0RE_1LD---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_14994_01 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1LF_1RE1LC_0RG1LF_0RD0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1RF_1LE1RC_0LG1RF_0LD0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_14994_02 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1LF_1RE1LC_0RG1LF_1LD0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1RF_1LE1RC_0LG1RF_1RD0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14994_03 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1RA_1RE1RF_0RB1LF_0LC0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14994_04 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD0LA_1LE0RB_0LA0LF_0LG---_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14994_05 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD1RA_1RE0LA_1RF0LE_1LD---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14994_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD---_0LE1RB_0LG0RF_1LD1RG_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14994_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_0LE0RF_1RE1RC_1LC1RE_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14994_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_0LB0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_0RB0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14994_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_0LD---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_0RD---_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14994_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_1LE0LB_1RB1LF_0LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0RG_1RE0RB_1LB1RF_0RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14994_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_1LE0LB_1RF1LC_0LB0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0RG_1RE0RB_1LF1RC_0RB0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14994_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_1LE0LB_1RF1LC_0LB1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0RG_1RE0RB_1LF1RC_0RB1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14994_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_1LE0LB_1RF1LC_0LD1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0RG_1RE0RB_1LF1RC_0RD1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14994_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0RG_0LE0RF_1RE1RC_1LC1RE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
