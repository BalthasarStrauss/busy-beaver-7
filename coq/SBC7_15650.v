(* SBC7_15650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15650_00 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LD0RA_0LE---_1RF0LF_0RA0RG_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15650_01 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD0LD_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15650_02 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD0LD_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15650_03 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB1RE_0LF---_1RD0LD_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_15650_04 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF1LD_0RE0LC_---0LB_1LA0RA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_0RF1RD_0LE0RC_---0RB_1RA0LA_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C D [1] [1] [1;0;1] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_15650_05 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RB1LD_0LE---_1LF1LA_0RA0LB_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_0LB1RD_0RE---_1RF1RA_0LA0RB_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C F [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15650_06 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RC0RD_0RA1LE_0LF---_0LG0LA_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15650_07 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RF0RD_1RE1LD_1LA0RF_0RB0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15650_08 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RF1RD_1LA0RE_0RB0LD_---0LD_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15650_09 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RF1RD_1LA0RE_0RB1LC_---0LD_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15650_10 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RB0RD_0RC1LE_0LF---_0LG0LA_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15650_11 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RB1LD_1LE1LB_1LF0RF_0RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_1LB1RD_1RE1RB_1RF0LF_0LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15650_12 : ~halts (TM_from_str "1RB1LC_1RC---_0LA1RD_0RE1LD_0RG0RF_0RC0LB_0LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C D F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15650_13 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0LG_1LF0RE_1RD1LE_1LB1LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_0RD0RG_1RF0LE_1LD1RE_1RB1RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=011010 d1a=- *)
Lemma sbc7_15650_14 : ~halts (TM_from_str "1RB1LC_1RC---_0LD1LC_0RE0LA_1RF1RE_0RG0RE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.
