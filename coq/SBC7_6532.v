(* SBC7_6532.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6532) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6532_00 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LA1RD_1RE0RF_1RF0LG_0RB---_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_01 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_0LF0RD_0RG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_0RF0LD_0LG---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_02 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_0LF1RA_0RG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_0RF1LA_0LG---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_03 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_0LF1RG_0RG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_0RF1LG_0LG---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_04 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_1LF0RD_1RD---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_1RF0LD_1LD---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_05 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_1LF1LF_1RD---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_1RF1RF_1LD---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_06 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_1LF1RA_0RE---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_1RF1LA_0LE---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_07 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_1LF1RG_0RE---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_1RF1LG_0LE---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_08 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_1LF1RG_1RD---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_1RF1LG_1LD---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_09 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_1RD0LF_0RG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_1LD0RF_0LG---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6532_10 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_1RD1LF_1RD---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_1LD1RF_1LD---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6532_11 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_1RE0LB_1LC0RF_0RD1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_1LE0RB_1RC0LF_0LD1LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6532_12 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_1RE0LB_1LC0RF_0RD1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_1LE0RB_1RC0LF_0LD1LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6532_13 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_1RE0LB_1LC0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_1LE0RB_1RC0LF_0LG1LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6532_14 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RA0LD_1LE1RD_1RF0LF_0LD0RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
