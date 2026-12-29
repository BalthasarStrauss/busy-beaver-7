(* SBC7_5303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5303_00 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RE1LD_1RA0LF_1RA0RE_1LC0LB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0RB_0LC0LE_0RA0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE0LB_0RC0RE_0LA0RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5303_02 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0RC_0LC0LB_0RA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE0LC_0RC0RB_0LA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_03 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0RC_0LC0LE_0RA0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE0LC_0RC0RE_0LA0RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_04 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0RC_0LC0LE_0RA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE0LC_0RC0RE_0LA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_05 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0RC_0LC0LE_0RA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE0LC_0RC0RE_0LA1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_06 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0RC_0LC0LE_0RA1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE0LC_0RC0RE_0LA1LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5303_07 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LB_0RD0LB_---0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RB_0LD0RB_---0LA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_08 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LF_0LC0LE_0RA0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RF_0RC0RE_0LA0RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_09 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LF_0LC0LE_0RA0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RF_0RC0RE_0LA0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LF_0LC0LE_0RA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RF_0RC0RE_0LA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LF_0LC0LE_0RA1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RF_0RC0RE_0LA1RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_12 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LF_0LC0LE_0RA1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RF_0RC0RE_0LA1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_13 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LF_0LC0LE_0RA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RF_0RC0RE_0LA1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5303_14 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LF_0LC0LE_0RA1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RF_0RC0RE_0LA1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
