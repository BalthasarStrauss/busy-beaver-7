(* SBC7_15057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15057_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RA0LD_1LE---_1RA0LF_0LC0RA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0LA0RD_1RE---_1LA0RF_0RC0LA_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15057_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RA0LD_1LE---_1RF0LF_0LC0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0LA0RD_1RE---_1LF0RF_0RC0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15057_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RA0LD_1LE---_1RF0LF_0LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0LA0RD_1RE---_1LF0RF_0RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15057_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RB0LD_0LE0LD_1RF1LD_0RB---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15057_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RD1RD_0RB1LE_0LG0RA_0LC---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_15057_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LA0RD_0RA1LE_1LF0RE_0LC0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RA0LD_0LA1RE_1RF0LE_0RC0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F F A [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15057_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LF1LD_0RE---_0RG0RA_1RE0LB_1LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RF1RD_0LE---_0LG0LA_1LE0RB_1RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15057_07 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1LC_0RB1RA_0LC---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15057_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1LC_0RB1RA_0LC---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15057_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1RD_0RB1LC_0LC---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15057_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1RE1LC_0RE1LF_0LC---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15057_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_1RE1RB_0RC0LF_0RE0LD_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15057_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RB0LD_1RE1LF_1LA1RC_---1LE_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15057_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RC1RD_1RB1LE_---0LF_1LC1RB_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_15057_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD1LB_0LF0RE_0RA0LD_---1LC_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B D [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1;1] 15000%N. Qed.
