(* SBC7_19865.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19865) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19865_00 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA1RC_1LC0RE_---1RD_1LG0LG_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1RA1LC_1RC0LE_---1LD_1RG0RG_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_19865_01 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA1RD_0RC0LE_1LF0RA_0LG---_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1RA1LD_0LC0RE_1RF0LA_0RG---_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19865_02 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LC1RB_0LA1RE_---0RB_0LG0RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1RC1LB_0RA1LE_---0LB_0RG0LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19865_03 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LD1LF_1LE0RG_1LA1RE_1LC0LC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1RD1RF_1RE0LG_1RA1LE_1RC0RC_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19865_04 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LD1RG_0LE---_1LF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19865_05 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19865_06 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19865_07 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19865_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_0LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19865_09 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0LG---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0RG---_0RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19865_10 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0LG---_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0RG---_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19865_11 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0LG---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0RG---_1LB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19865_12 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LE_0RA0LA_0LG---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RE_0LA0RA_0RG---_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19865_13 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0RA_0RA0LA_0LG---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0LA_0LA0RA_0RG---_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19865_14 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB1LE_0RA0LA_0LG---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB1RE_0LA0RA_0RG---_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
