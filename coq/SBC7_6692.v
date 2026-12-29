(* SBC7_6692.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6692) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6692_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_0RA1RF_1RB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6692_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_0RA1RF_1RB0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6692_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_1RA1RF_0LB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6692_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_1RA1RF_0LB0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6692_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_1RA1RF_0LB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6692_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_1RA1RF_1RB0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6692_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_1RC1RF_0LB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6692_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_1RC1RF_0LB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6692_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_1RC1RF_1RB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6692_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_1RC1RF_1RB0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6692_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_1LE0RC_1RB0LF_0LC1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_1RE0LC_1LB0RF_0RC1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6692_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_1LE1LA_0LB0LF_0LC1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_1RE1RA_0RB0RF_0RC1LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6692_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_1LE1LA_1RB0LF_0LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_1RE1RA_1LB0RF_0RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6692_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RF0LD_1LE0RA_1LC0LF_0LC0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LF0RD_1RE0LA_1RC0RF_0RC0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6692_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RF0LD_1LE0RC_0LC0LE_0RA1RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LF0RD_1RE0LC_0RC0RE_0LA1LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
