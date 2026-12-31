(* SBC7_14791.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14791) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14791_00 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0LE_0LA0LE_1LF0RA_1LG---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD0RE_0RA0RE_1RF0LA_1RG---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14791_01 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0LG_1RA0LE_0LC1LF_0RA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD0RG_1LA0RE_0RC1RF_0LA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14791_02 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0LG_1RA0LE_0LC1LF_0RA0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD0RG_1LA0RE_0RC1RF_0LA0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14791_03 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD1LE_0LA0LE_1LF0RA_1LG---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD1RE_0RA0RE_1RF0LA_1RG---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14791_04 : ~halts (TM_from_str "1RB0RD_1RC0RF_0LD0LD_0RB1LE_0LG0LF_1RA0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14791_05 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA---_0LF0LE_1LF0LC_1LG0RG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA---_0RF0RE_1RF0RC_1RG0LG_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14791_06 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0RD_0RF0LE_1LC---_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14791_07 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0RE_0RC0LE_0RF1RG_1LG1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14791_08 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA1RD_0LF0LE_1LF0LG_1LC0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA1LD_0RF0RE_1RF0RG_1RC0LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14791_09 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA1RF_---0LE_1RF0LC_1LE1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14791_10 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LC1LD_1RB0LE_0LB1LG_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RC1RD_1LB0RE_0RB1RG_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14791_11 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LC1LD_1RB0LE_0LB1LG_1LE1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RC1RD_1LB0RE_0RB1RG_1RE1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_14791_12 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0LF_1RE---_0LC1LB_1LE0RA_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=111101 d1a=11 *)
Lemma sbc7_14791_13 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA1RF_0LE---_1LC1RA_0RE0LG_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [1] [0;1;0;1] [1] [0;0;1;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14791_14 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LC1LD_1RF0LE_0LB1RG_---0RA_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_0RC1RD_1LF0RE_0RB1LG_---0LA_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
