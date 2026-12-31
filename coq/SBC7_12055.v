(* SBC7_12055.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12055) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_12055_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG0LD_0LE1LF_1LF---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_12055_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG0LD_0LE1LF_1RA---_1RA0RG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_12055_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG0LD_0LE1LF_1RA---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12055_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG0LD_1LE0RB_1RA1RE_1RB---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12055_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG0LD_1LE1LF_1RC---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12055_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LA0LD_0LE0RD_1LF---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_12055_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LA0LD_0LE1LF_1LF---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_12055_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LA0LD_0LE1LF_1RA---_1RA0RG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_12055_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LA0LD_0LE1LF_1RA---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_12055_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LA0LD_1LE1LF_1RC---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12055_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LA0LD_1RE0LF_1RC1LB_---0LE_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RA0RD_1LE0RF_1LC1RB_---0RE_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=011 *)
Lemma sbc7_12055_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LA1LD_1LE0LC_1RA1RE_0RE0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12055_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LB_1LE1LD_1RA---_1RG1RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12055_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LD_0LE---_1LF0LD_0LG0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD0RD_0RE---_1RF0RD_0RG0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_12055_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LD_1LE---_1LF1LG_0LG0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD0RD_1RE---_1RF1RG_0RG0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
