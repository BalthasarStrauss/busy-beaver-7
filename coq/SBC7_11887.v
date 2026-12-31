(* SBC7_11887.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11887) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11887_00 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE0LB_1RA1LE_0RB0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11887_01 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE0LB_1RA1LE_0RB0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11887_02 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE0LG_1RA1LE_0RB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11887_03 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE1LF_1RA1LE_0RB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11887_04 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1RE0LB_1RA1LE_0RB0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11887_05 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1RE0LB_1RA1LE_0RB0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11887_06 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1RE0LB_1RA1LE_0RB0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11887_07 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1RE1LF_1RA1LE_0RB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11887_08 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD0RB_1LE1LB_0RA1LB_---0RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD0LB_1RE1RB_0LA1RB_---0LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11887_09 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD0RB_1LE1LB_0RA1LB_---0RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD0LB_1RE1RB_0LA1RB_---0LG_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11887_10 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD0RB_1LE1LB_0RA1LB_---0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD0LB_1RE1RB_0LA1RB_---0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11887_11 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD0RD_1RE---_0RF1RE_1LF1LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD0LD_1LE---_0LF1LE_1RF1RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11887_12 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LC_1RE1LB_---0LA_0RA0LD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RC_1LE1RB_---0RA_0LA0RD_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11887_13 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LC_1RE1LB_---0LA_0RA0LD_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RC_1LE1RB_---0RA_0LA0RD_0LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11887_14 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LC_1RE1LB_---0LA_0RA0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RC_1LE1RB_---0RA_0LA0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
