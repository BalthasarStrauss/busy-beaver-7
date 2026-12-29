(* SBC7_4408.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4408) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4408_00 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0LA0RE_1RF0LC_0RD0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4408_01 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0LA0RE_1RF0LC_0RD0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4408_02 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0LA0RE_1RF1RA_0RD0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4408_03 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0LA0RE_1RF1RA_0RD0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4408_04 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0LA0RE_1RF1RA_0RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4408_05 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0LA0RE_1RF1RG_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4408_06 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0LA0RE_1RF1RG_0RD0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4408_07 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0LA0RE_1RF1RG_0RD0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4408_08 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0LA0RE_1RF1RG_0RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4408_09 : ~halts (TM_from_str "1RB0LG_1LC0LD_---0LD_1LA1RE_0RF0LB_1RB0RA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_---0RD_1RA1LE_0LF0RB_1LB0LA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4408_10 : ~halts (TM_from_str "1RB0LG_1LC0LD_---0LD_1LA1RE_0RF0LB_1RB0RF_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_---0RD_1RA1LE_0LF0RB_1LB0LF_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4408_11 : ~halts (TM_from_str "1RB0LG_1LC0LD_---0LD_1LA1RE_0RF0LC_1RB0RA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_---0RD_1RA1LE_0LF0RC_1LB0LA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4408_12 : ~halts (TM_from_str "1RB0LG_1LC0LD_---0LD_1LA1RE_0RF0LC_1RB0RF_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_---0RD_1RA1LE_0LF0RC_1LB0LF_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_4408_13 : ~halts (TM_from_str "1RB0LG_1LC0LD_---0RB_1LE0RA_1RF1LG_1RA0RE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_---0LB_1RE0LA_1LF1RG_1LA0LE_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4408_14 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RB0RD_1LE1LC_1RF1LA_1RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
