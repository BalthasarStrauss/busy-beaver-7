(* SBC7_4982.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4982) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4982_00 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0RF_1RB1RF_1LD0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4982_01 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0RF_1RB1RF_1LD0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4982_02 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE1RB_1RF0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4982_03 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0RE0LC_1RB1LF_0LE0RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4982_04 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0RE0LE_1RB0LF_1RC0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4982_05 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0RE0LE_1RB0LF_1RC1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4982_06 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RF_0LE---_1RB0LB_1RB0RD_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4982_07 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RF_0LE---_1RB0LB_1RB1RD_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4982_08 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RF_0LE---_1RB0LB_1RB1RD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4982_09 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RF_0LE1LB_1RB1LD_1RB0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4982_10 : ~halts (TM_from_str "1RB0RB_0RC1LG_1RD1RA_1RE0LF_0LF0LB_1RB1LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4982_11 : ~halts (TM_from_str "1RB0RB_0RC1LG_1RD1RF_1RE0LF_0LF0LB_1RB1LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110010 d1a=- *)
Lemma sbc7_4982_12 : ~halts (TM_from_str "1RB0RB_0RC1RA_0LD0RF_1LE0LG_1LF0LE_1LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LA_0RD0LF_1RE0RG_1RF0RE_1RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110010 d1a=- *)
Lemma sbc7_4982_13 : ~halts (TM_from_str "1RB0RB_0RC1RA_0LD0RF_1LE0LG_1LF0LE_1LA0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LA_0RD0LF_1RE0RG_1RF0RE_1RA0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110010 d1a=- *)
Lemma sbc7_4982_14 : ~halts (TM_from_str "1RB0RB_0RC1RA_0LD0RF_1LE1LG_1LF0LE_1LA0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LA_0RD0LF_1RE1RG_1RF0RE_1RA0RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.
