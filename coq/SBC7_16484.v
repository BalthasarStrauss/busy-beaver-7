(* SBC7_16484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16484_00 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RC1RE_---0RF_0RB0LC_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16484_01 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RC1RE_---0RF_0RB0LC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16484_02 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RC1RE_---0RF_0RB0LF_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16484_03 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RC1RE_---0RF_0RB0LF_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16484_04 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RE---_1LA0RF_0RB0LC_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16484_05 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RE---_1LA0RF_0RB0LE_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16484_06 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RE---_1LA0RF_0RB0LF_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16484_07 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RE---_1LF0RF_0RB0LC_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16484_08 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1RD_1LE0LF_0RG0RF_---0RB_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16484_09 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1RD_1RE---_1LF0RF_0RB0LC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16484_10 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LD0LB_0RE0LE_0RF1LA_1LG1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RD0RB_0LE0RE_0LF1RA_1RG1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16484_11 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LD0LB_0RE0LE_1RF1LA_1LC0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RD0RB_0LE0RE_1LF1RA_1RC0LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16484_12 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RD0RB_1RE---_1LF0RA_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16484_13 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA0RD_0LE0LB_1RD1RF_0RG---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0RA0LD_0RE0RB_1LD1LF_0LG---_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16484_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RE1LD_1LE0LF_1RD0LA_0LE1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0LE1RD_1RE0RF_1LD0RA_0RE1LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
