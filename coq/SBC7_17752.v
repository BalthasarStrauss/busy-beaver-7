(* SBC7_17752.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17752) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17752_00 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RG_1LB1LF_0RC1LD_0LE0LA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD1LG_1RB1RF_0LC1RD_0RE0RA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17752_01 : ~halts (TM_from_str "1RB---_0RC1RF_1LC1LD_0LE1LG_1LF0LC_1LG0RB_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RC1RD_0RE1RG_1RF0RC_1RG0LB_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17752_02 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_0RE1LG_0LF1RB_1LD0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_0LE1RG_0RF1LB_1RD0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_17752_03 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LF_0LB0RE_0RB0RC_1LG0LA_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RF_0RB0LE_0LB0LC_1RG0RA_1RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17752_04 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RB_1LE0LA_1LF0LG_0RD0LD_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LD0LB_1RE0RA_1RF0RG_0LD0RD_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17752_05 : ~halts (TM_from_str "1RB---_1LC0LA_0LF0RD_0LA1RE_0RB0LC_1LD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RF0LD_0RA1LE_0LB0RC_1RD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17752_06 : ~halts (TM_from_str "1RB---_1LC0LA_0RF1LD_0LE0LF_1LB0RG_1LG0LC_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0LF1RD_0RE0RF_1RB0LG_1RG0RC_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17752_07 : ~halts (TM_from_str "1RB---_1LC0LC_0LE1RD_0RF0RB_1RA1LF_0LB0RG_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE1LD_0LF0LB_1LA1RF_0RB0LG_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17752_08 : ~halts (TM_from_str "1RB---_1LC0LC_0LF1RD_1LF0RE_1RD1LE_0RD0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RF1LD_1RF0LE_1LD1RE_0LD0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17752_09 : ~halts (TM_from_str "1RB---_1LC0LC_0RE1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LE1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17752_10 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0RD_0LF1RE_1LF1RB_0RC0LG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA0LD_0RF1LE_1RF1LB_0LC0RG_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17752_11 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0RD_0LF1RE_1LF1RB_1RB0LG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA0LD_0RF1LE_1RF1LB_1LB0RG_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17752_12 : ~halts (TM_from_str "1RB---_1LC0LD_0RE1RD_0LF1RC_1LD1RC_0RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LE1LD_0RF1LC_1RD1LC_0LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17752_13 : ~halts (TM_from_str "1RB---_1LC0LE_0RE0RD_0LG1LC_0LA1RF_1LG0RC_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LE0LD_0RG1RC_0RA1LF_1RG0LC_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17752_14 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_1LE1LG_0RB1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LF1RD_1RE1RG_0LB1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
