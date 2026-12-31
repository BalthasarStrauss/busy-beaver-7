(* SBC7_19713.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19713) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19713_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RG_0RA1LF_0LD---_1LB0LA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LG_0LA1RF_0RD---_1RB0RA_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19713_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0LA_1LE0RB_0LA0LF_0LG---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19713_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0LA_1LE0RB_0LA0LF_0LG---_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19713_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RB_1LD1RA_0LB0LF_0LA1RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19713_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LC1LA_0LA1RF_0RB0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19713_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1RE1LA_0LA1RF_---0LA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19713_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1RE1LA_0LA1RF_0RB0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19713_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RB_0LA0LF_1LD1LB_0LA1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LB_0RA0RF_1RD1RB_0RA1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19713_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RB_0LA0LF_1LD1LB_0LA1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LB_0RA0RF_1RD1RB_0RA1RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_19713_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RF_0LA0RA_1LD1LB_0LD0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LF_0RA0LA_1RD1RB_0RD0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19713_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RF_0LA0RB_0LA1LE_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19713_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RG_0RE0LB_1LF0RF_0LC1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LG_0LE0RB_1RF0LF_0RC1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19713_12 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0RF_1RE0RB_1LB1RC_1RG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19713_13 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LG---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0RF_1RE0RB_1LB1RC_1RG---_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19713_14 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0LG_1LE0LB_1RF1LC_---0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0RG_1RE0RB_1LF1RC_---0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
