(* SBC7_3666.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3666) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3666_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_0LE0RF_1LA1RE_0RB1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3666_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_0LE0RF_1LA1RE_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3666_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_1LA0RF_1LA1RD_0RB1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3666_03 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_1LA0RF_1LA1RD_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3666_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_1LA0RF_1LA1RE_0RB1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3666_05 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_1LA0RF_1LA1RE_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3666_06 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LB0RF_1LE1RB_1LF0RA_0RF1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0RB0LF_1RE1LB_1RF0LA_0LF1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3666_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LB0RF_1LE1RB_1LF0RA_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0RB0LF_1RE1LB_1RF0LA_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3666_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LB0RF_1LE1RB_1LF0RA_1LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0RB0LF_1RE1LB_1RF0LA_1RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3666_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LB1LA_1LE1RB_1LF0RA_0RF1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0RB1RA_1RE1LB_1RF0LA_0LF1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3666_10 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LB1LA_1LE1RB_1LF0RA_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0RB1RA_1RE1LB_1RF0LA_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3666_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LB1LA_1LE1RB_1LF0RA_1LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0RB1RA_1RE1LB_1RF0LA_1RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3666_12 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD---_1RF0LE_1LA0RC_1LA0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3666_13 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD---_1RF0LE_1LA0RC_1LD0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3666_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD---_1RF0LE_1LA1RE_0LE0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
