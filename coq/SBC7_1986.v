(* SBC7_1986.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1986) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_1986_00 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RE_0RA1RE_0RD0RF_0LF0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_1986_01 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RE_0RA1RE_0RD0RF_0LG---_0LG1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_1986_02 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RE_0RA1RE_0RD1RF_0LG---_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_1986_03 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RE_0RA1RE_0RD1RF_0LG---_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_04 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RF_0LA0RE_1LF0RG_1RE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LF_0RA0LE_1RF0LG_1LE---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LD_0LG1RE_0RF---_1RB0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RD_0RG1LE_0LF---_1LB0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LD_0LG1RE_0RF---_1RB0RA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RD_0RG1LE_0LF---_1LB0LA_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_07 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LD_0LG1RE_0RF---_1RB0RF_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RD_0RG1LE_0LF---_1LB0LF_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_08 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LD_0LG1RE_0RF---_1RB0RF_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RD_0RG1LE_0LF---_1LB0LF_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA0RE_1LF---_1RF0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA0LE_1RF---_1LF0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA0RE_1LF---_1RF0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA0LE_1RF---_1LF0LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA0RE_1LF---_1RG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA0LE_1RF---_1LG---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1986_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA0RE_1LF---_1RG0RA_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA0LE_1RF---_1LG0LA_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA0RE_1LF0RG_1RE---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA0LE_1RF0LG_1LE---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1986_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA0RE_1LF0RG_1RE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA0LE_1RF0LG_1LE---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
