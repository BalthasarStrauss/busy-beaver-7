(* SBC7_775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_775_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_0LC0RA_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_0LC0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_0LC0RA_0RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_1LD0RA_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_1LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_775_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RG1LE_1RF0LC_1LD0RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_1RA1LE_1RF0LE_0LD0RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_1RG1LE_1RF0LC_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_1RG1LE_1RF0LC_1LD0RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_775_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_0RE0RA_0LC0LA_1RB0LG_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_0LE0LA_0RC0RA_1LB0RG_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_0RE1LA_0LC1RB_1LA0LE_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_0LE1RA_0RC1LB_1RA0RE_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_0RE1LA_0LC1RB_1LA0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_0LE1RA_0RC1LB_1RA0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_0RE1LA_0LC1RB_1LA0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_0LE1RA_0RC1LB_1RA0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_775_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_0RE1LA_0LC1RB_1LG0LE_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_0LE1RA_0RC1LB_1RG0RE_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
