(* SBC7_11870.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11870) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11870_00 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LB_1RA1LE_0RG0RA_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11870_01 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LB_1RA1LE_0RG0RA_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11870_02 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LB_1RA1LE_0RG0RA_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11870_03 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LB_1RA1LE_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11870_04 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LG_1RA1LE_0RG0RA_0LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11870_05 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LG_1RA1LE_0RG0RA_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11870_06 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LG_1RA1LE_0RG0RA_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11870_07 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LG_1RA1LE_0RG0RA_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11870_08 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LG_1RA1LE_0RG0RA_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11870_09 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE1LF_1RA1LE_0RG0RA_0LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11870_10 : ~halts (TM_from_str "1RB1RF_0LC---_0RF1RD_1LE0RA_1LF1LD_1RD0LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0LF1LD_1RE0LA_1RF1RD_1LD0RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11870_11 : ~halts (TM_from_str "1RB1RF_0LC---_0RF1RD_1LE0RC_1RF0LC_0LD0RG_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11870_12 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LB_1RA1LE_0RG0RA_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11870_13 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LB_1RA1LE_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11870_14 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE1LC_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
