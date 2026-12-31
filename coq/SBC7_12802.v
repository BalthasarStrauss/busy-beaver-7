(* SBC7_12802.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12802) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12802_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1RB1LE_1RD0LC_1RC0RF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12802_01 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB0RD_0LC0RA_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB0LD_0RC0LA_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12802_02 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB0RD_1RB0RA_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB0LD_1LB0LA_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12802_03 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_0LE0LF_1LE0LF_1LB1RD_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12802_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LA_0LB1LE_0LF1LE_1RA0LC_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RA_0RB1RE_0RF1RE_1LA0RC_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=100001 d1a=- *)
Lemma sbc7_12802_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LB_1RD0LE_1RA0LF_0LB1LC_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [1] [0;1;0] [1] [1;0;0;0;1;1] [1;0;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12802_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD0LF_0RB0RA_0LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12802_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1RB1LE_0LC1LF_0RB0RA_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12802_08 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LB_1RE0LF_1LF0LG_1LD0LF_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12802_09 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LE_1LC0LF_1LF0LC_1LA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RE_1RC0RF_1RF0RC_1RA0LG_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12802_10 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LF_1LE0LG_0LC0RC_0LB0RE_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12802_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RE_1RE1LB_1RF1LC_1LB0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12802_12 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LE_1LE1LB_0LF0RF_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0RE_1RE1RB_0RF0LF_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12802_13 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1RD1LF_0LC0LG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1LD1RF_0RC0RG_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12802_14 : ~halts (TM_from_str "1RB---_1RC1LC_0LD1LF_1RF1LE_0LF1LA_0RG0LC_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0RD1RF_1LF1RE_0RF1RA_0LG0RC_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
