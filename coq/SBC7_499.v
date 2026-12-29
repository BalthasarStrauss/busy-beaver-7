(* SBC7_499.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 499) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_499_00 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0LE0RA_0LF0RD_1RA1LG_0LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_499_01 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0LE0RG_0LF0RD_1RA1LD_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_499_02 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0LE0RG_0LF0RD_1RA1LD_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_499_03 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0RB0RA_0LF1RD_1RG0LB_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_499_04 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB---_0LF0LA_0RG0LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB---_0RF0RA_0LG0RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_499_05 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB---_0LF0LA_0RG0LB_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB---_0RF0RA_0LG0RB_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_499_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB---_0LF0LA_0RG0LB_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB---_0RF0RA_0LG0RB_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_499_07 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB0RA_0LF0LG_0LD0LB_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB0LA_0RF0RG_0RD0RB_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_499_08 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1LA_0LF0LA_0RG0LB_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1RA_0RF0RA_0LG0RB_0LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_499_09 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1LE_0LF0LA_0RG0LB_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1RE_0RF0RA_0LG0RB_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_499_10 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1LG_0LF0LA_0RG0LB_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1RG_0RF0RA_0LG0RB_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_499_11 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1LG_0LF0RD_0RG0LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1RG_0RF0LD_0LG0RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_499_12 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1RD_1LF0LB_0LG0RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1LD_1RF0RB_0RG0LG_0LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_499_13 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1RB0LB_0LD0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_499_14 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1RB0LB_0LD0RB_0RE0RG_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
