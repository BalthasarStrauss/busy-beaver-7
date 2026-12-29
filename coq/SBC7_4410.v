(* SBC7_4410.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4410) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4410_00 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RA0LD_1RA0LF_1RD0RE_1RB0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4410_01 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RA0LD_1RA1LF_1RD0RE_0LD1RC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4410_02 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RC0LD_1RA1LF_---0RD_0LA1LB_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_0LC0RD_1LA1RF_---0LD_0RA1RB_0RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4410_03 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RE0LD_1RA1LF_---0RD_0LA0LB_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_0LE0RD_1LA1RF_---0LD_0RA0RB_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4410_04 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RF0LD_1RA0LA_1RC0RE_1RD0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4410_05 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RF0LD_1RA1LF_---0RC_1LG1RA_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_0LF0RD_1LA1RF_---0LC_1RG1LA_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4410_06 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LC1LD_1LA1LE_0LA1RF_1RD0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1RC1RD_1RA1RE_0RA1LF_1LD0LF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4410_07 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LF0LD_1RA1LF_---0RD_0LA1LB_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1RF0RD_1LA1RF_---0LD_0RA1RB_0RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4410_08 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RA0LD_1RA1LF_---0RC_0LA1LB_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LA0RD_1LA1RF_---0LC_0RA1RB_0RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4410_09 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RA0LD_1RA1LF_---0RD_0LA1LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LA0RD_1LA1RF_---0LD_0RA1RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4410_10 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RA0LD_1RA1LF_---0RD_0LA1LB_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LA0RD_1LA1RF_---0LD_0RA1RB_0RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4410_11 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4410_12 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4410_13 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4410_14 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RB0LD_1RA1LF_---0RD_0LA1LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_1LB0RD_1LA1RF_---0LD_0RA1RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
