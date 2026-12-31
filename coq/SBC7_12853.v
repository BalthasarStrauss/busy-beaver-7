(* SBC7_12853.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12853) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12853_00 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LB_1LF0RA_0RE1RF_0RC0RG_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12853_01 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LD_1RA1LF_0LD0RE_0LG0LA_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RD_1LA1RF_0RD0LE_0RG0RA_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12853_02 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0LB1RE_0RF0RD_1LG1RE_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0RB1LE_0LF0LD_1RG1LE_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12853_03 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0LB_0LE1LA_1RA0LG_0LE0RG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RD0RB_0RE1RA_1LA0RG_0RE0LG_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12853_04 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0LD_1RD1RE_0LB1LA_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0RD_1LD1LE_0RB1RA_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12853_05 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1RA0LE_0LG1RA_0LD0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1LA0RE_0RG1LA_0RD0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12853_06 : ~halts (TM_from_str "1RB---_1LC1LF_1RF1RD_0RE0LD_1LB1RE_0RG0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12853_07 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_1RG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10110 d1=01110 d1a=01 *)
Lemma sbc7_12853_08 : ~halts (TM_from_str "1RB---_1LC1LG_0LE0LD_1LB0LD_0LF0LA_0LG1RB_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RE0RD_1RB0RD_0RF0RA_0RG1LB_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;0;0;1] [0] [1;0;1;1;0] [0;1;1;1;0] [0;0;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12853_09 : ~halts (TM_from_str "1RB---_1LC1LG_0RA0LD_1LE---_1RF0LF_0LC0RF_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LA0RD_1RE---_1LF0RF_0RC0LF_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12853_10 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_1LB0RE_1RF0LG_0RC0LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_1RB0LE_1LF0RG_0LC0RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12853_11 : ~halts (TM_from_str "1RB---_1LC1LG_1RF1LD_0LE1LA_1LF1LB_1LB0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LF1RD_0RE1RA_1RF1RB_1RB0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12853_12 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE0RC_1LF1RG_1RE1LD_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_12853_13 : ~halts (TM_from_str "1RB---_1LC1RA_1LG0RD_0LC1RE_1LF0RG_0LD0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RG0LD_0RC1LE_1RF0LG_0RD0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12853_14 : ~halts (TM_from_str "1RB---_1LC1RB_1LF0LD_0LE1RF_0RF1RC_0RB0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF0RD_0RE1LF_0LF1LC_0LB0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
