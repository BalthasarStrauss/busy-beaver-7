(* SBC7_19280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19280_00 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0LE_1RA0RB_0LF0RD_1RB0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19280_01 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1LE0LD_0LA0LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD0LA_1RE0RD_0RA0RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19280_02 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1LE0LD_0LA0LF_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD0LA_1RE0RD_0RA0RF_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19280_03 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19280_04 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19280_05 : ~halts (TM_from_str "1RB0RG_1RC1LF_0LD---_1RF0LE_1LD1RE_0LB1RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19280_06 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0LE_1LE1LG_0LB0RB_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0RE_1RE1RG_0RB0LB_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19280_07 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1LE0LD_1RE0RB_0LD0RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19280_08 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1LE0LD_1RF0LD_0RF0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19280_09 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RF0LE_1LD0LC_1RC0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19280_10 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1LG_---0LE_1RF1RF_1LB0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1RG_---0RE_1LF1LF_1RB0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19280_11 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1LG_---1LE_1LF0RD_1LB0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1RG_---1RE_1RF0LD_1RB0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19280_12 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1LG_---1LE_1LF1LF_1LB0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1RG_---1RE_1RF1RF_1RB0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19280_13 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1LG_---1LE_1RD1LF_1LB0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1RG_---1RE_1LD1RF_1RB0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19280_14 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0RG_1LE0RB_1RA0LB_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
