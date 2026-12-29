(* SBC7_3103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_00 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0LG_1RE---_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0RG_1LE---_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_01 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0LG_1RE---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0RG_1LE---_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_02 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0LG_1RE---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0RG_1LE---_0LG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_03 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0RA_0RG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0LA_0LG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_04 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0RA_1RF0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0LA_1LF0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_05 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0RB_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0LB_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_06 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0RB_1RF0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0LB_1LF0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_07 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LC1LA_1LF0RB_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RC1RA_1RF0LB_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_3103_08 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RD0RB_1RE---_1LF1RC_1LG0LF_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LD0LB_1LE---_1RF1LC_1RG0RF_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3103_09 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RD1LC_1RF1RE_1LA0RG_1RE0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3103_10 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RE0RD_1LB---_0RF1LG_1RG0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3103_11 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RE0RD_1LB0RC_1RF1LG_1LD1RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3103_12 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1LD_0LE1LF_1LB1RG_0RG---_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_13 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1RD_1LA0LG_1LD0RA_1LC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1LD_1RA0RG_1RD0LA_1RC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3103_14 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1RD_1LA0LG_1LD0RA_1RB0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1LD_1RA0RG_1RD0LA_1LB0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
