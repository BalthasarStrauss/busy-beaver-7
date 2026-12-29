(* SBC7_3621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3621_00 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RF1LD_1LE0RB_0LC1RG_0LD0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LF1RD_1RE0LB_0RC1LG_0RD0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3621_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RF1LD_1LE0RB_0LC1RG_0RD0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LF1RD_1RE0LB_0RC1LG_0LD0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3621_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RF1LD_1LE0RB_0LC1RG_0RD0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LF1RD_1RE0LB_0RC1LG_0LD0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3621_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RF1LD_1LE0RB_0LC1RG_1LB0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LF1RD_1RE0LB_0RC1LG_1RB0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3621_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RF1LD_1LE0RE_0LC1LG_0RD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LF1RD_1RE0LE_0RC1RG_0LD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3621_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_---1RD_0LF0RE_1LD0RA_0RA1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3621_06 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3621_07 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3621_08 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_1RE1LF_0RB---_1LG0LA_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_0RD0RC_1LE1RF_0LB---_1RG0RA_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3621_09 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LE0RD_0RA1LC_0LF1RD_1RC1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3621_10 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LE0RD_1RF1LC_0LD0RE_0RA0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3621_11 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LE1LD_0RA0RD_0LF0RE_1RD1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_3621_12 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LE1LD_0RA0RD_0LF1RD_1RC1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3621_13 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LE1LD_0RA0RD_0LF1RD_1RD1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3621_14 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RB0LE_0RB---_1RD0LA_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
