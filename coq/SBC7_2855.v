(* SBC7_2855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2855_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LG0LC_1RF0LG_0RB---_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2855_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LG0LC_1RF0LG_0RB---_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2855_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LG0LC_1RF0LG_0RB---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2855_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LG0LC_1RF1LG_0RB---_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2855_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LG0LC_1RF1LG_0RB---_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2855_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LG0LC_1RF1RF_0RB---_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2855_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LG0LC_1RF1RF_0RB---_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2855_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LG0LC_1RF1RF_0RB---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2855_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LG0LC_1RF1RF_0RB---_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2855_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD0LF_0LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD0RF_0RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2855_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD0LG_0RG---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD0RG_0LG---_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2855_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD0LG_0RG---_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD0RG_0LG---_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2855_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD0LG_1RB---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD0RG_1LB---_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2855_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD0LG_1RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD0RG_1LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2855_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
