(* SBC7_3486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3486_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RA_1LE1RD_1LF1LA_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LA_1RE1LD_1RF1RA_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_3486_01 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RE_1RC---_0LB0LF_0RG1LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LE_1LC---_0RB0RF_0LG1RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_3486_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RE_1RC---_1LA0LF_0RG1LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LE_1LC---_1RA0RF_0LG1RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_3486_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RE_1RC---_1RG1LF_0RF0LC_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RD_0LB1LA_0RB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_05 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RD_0LB1LA_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_06 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RD_0LB1LA_0RB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_07 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RD_0LB1LA_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_08 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RE_0LB1LA_0RB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_09 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RE_0LB1LA_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RE_0LB1LA_0RB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_11 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RE_0LB1LA_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RE_0LB1LA_0RB1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3486_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
