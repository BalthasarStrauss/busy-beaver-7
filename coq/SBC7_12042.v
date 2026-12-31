(* SBC7_12042.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12042) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12042_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_0LC1LF_1RF0LB_1RA0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12042_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_0LC1LF_1RF0LB_1RA1RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12042_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_0LC1LF_1RF1LC_1RA0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12042_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_0LC1LF_1RF1LC_1RA1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12042_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_0LC1LF_1RF1RF_1RA0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12042_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LA---_1LC0RF_1RB1LG_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RA0RD_1RA---_1RC0LF_1LB1RG_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12042_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LA0LE_1LC1RG_---1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RA0RD_1RA0RE_1RC1LG_---1RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12042_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LC1LF_1RF1RF_1RA0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12042_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LC1LF_1RF1RF_1RA0RG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12042_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LC1LF_1RG1RF_1RA0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12042_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LC1LF_1RG1RF_1RA0RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12042_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LC1LF_1RG1RF_1RA0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12042_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1RE0LG_1RA0LB_0RC---_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12042_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1RE0LG_1RA0LB_0RC---_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12042_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1RE0LG_1RA0LG_0RC---_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.
