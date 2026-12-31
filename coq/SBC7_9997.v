(* SBC7_9997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9997_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC0RE_---1RB_1LG0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC0LE_---1LB_1RG0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9997_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC0RE_---1RB_1LG1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC0LE_---1LB_1RG1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9997_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC0RE_---1RB_1RA1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC0LE_---1LB_1LA1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9997_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC0RE_---1RB_1RA1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC0LE_---1LB_1LA1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9997_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC0RE_0LC1RB_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC0LE_0RC1LB_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9997_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC0RE_0LC1RB_1LE1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC0LE_0RC1LB_1RE1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9997_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC0RE_0RF1RB_1LE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC0LE_0LF1LB_1RE1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9997_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC1RE_---0LF_1LG0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC1LE_---0RF_1RG0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9997_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RC1RE_---1LF_1LG0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_1LC1LE_---1RF_1RG0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9997_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0RE1LD_0LA1RB_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0LE1RD_0RA1LB_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9997_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0RE1LD_0LA1RB_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0LE1RD_0RA1LB_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9997_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0RE1LD_1LB1RB_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0LE1RD_1RB1LB_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9997_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0RE1LD_1LB1RB_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0LE1RD_1RB1LB_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_9997_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0RE1RB_0LA1LC_0LE0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0LE1LB_0RA1RC_0RE0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_9997_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0RE1RB_0LA1LC_0LE0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0LE1LB_0RA1RC_0RE0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
