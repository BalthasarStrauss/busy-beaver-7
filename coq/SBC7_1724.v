(* SBC7_1724.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1724) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_1724_00 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RG_1LE1LG_1RF1RG_1RC0LE_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_1724_01 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RG_1LE1LG_1RF1RG_1RC1RF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1724_02 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LA_1RE1LD_1RG1RF_0RA0RE_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1724_03 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LA_1RE1RA_0RF1RF_1RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1724_04 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LA_1RE1RA_1LE1RF_1RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1724_05 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_0LE1LD_1RE1RF_1RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1724_06 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF0LC_0LG0RF_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF0RC_0RG0LF_0LE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1724_07 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF0RG_1LA0RE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF0LG_1RA0LE_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1724_08 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1724_09 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1724_10 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1RE0LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1724_11 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1RE0LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1724_12 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1RE0LG_1LF1RE_1RA0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1724_13 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LE_1LE1LG_1RF1RG_0RC0RE_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RE_1RE1RG_1LF1LG_0LC0LE_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1724_14 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LE_1RA0RC_0LF0RG_1RG1LF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.
