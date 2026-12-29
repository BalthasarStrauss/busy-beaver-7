(* SBC7_4782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4782_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC1RG_1RF---_1RC1LD_0LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4782_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC1RG_1RF---_1RC1LG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4782_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC1RG_1RF0RG_0LE1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4782_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC1RG_1RF0RG_1RB1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_4782_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LE0LG_1LF0LB_0RA0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_4782_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LE1LB_0LF0LG_1RC---_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4782_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1RA1LF_1RA0LB_0RF1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4782_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1RA1LG_0LF0LB_0RD---_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4782_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LF_0RF0LD_1LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RF_0LF0RD_1RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4782_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LF_1RF0LD_0RA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RF_1LF0RD_0LA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4782_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LF_1RF0LD_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RF_1LF0RD_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4782_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LG_1RF0LD_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RG_1LF0RD_0LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4782_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LG_1RF0LD_0RA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RG_1LF0RD_0LA0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4782_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LG_1RF0LD_0RA0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RG_1LF0RD_0LA0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4782_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LG_1RF0LD_0RA0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RG_1LF0RD_0LA0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
