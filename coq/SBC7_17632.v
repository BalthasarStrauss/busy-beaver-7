(* SBC7_17632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_17632_00 : ~halts (TM_from_str "1RB---_1LC0RA_0LE1RD_1LE1RC_0LG0LF_1LE0RB_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE1LD_1RE1LC_0RG0RF_1RE0LB_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17632_01 : ~halts (TM_from_str "1RB---_1LC0RA_0RF0RD_1LE1RD_0LG1LF_1RE0LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF0LD_1RE1LD_0RG1RF_1LE0RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17632_02 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE1LE_0LC0LE_0RG1LF_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE1RE_0RC0RE_0LG1RF_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17632_03 : ~halts (TM_from_str "1RB---_1LC0RC_0LG1RD_0RB0RE_0LF0LC_1LB0RE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RG1LD_0LB0LE_0RF0RC_1RB0LE_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17632_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LC1LA_1LF1RE_1RB1LG_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_0RC1RA_1RF1LE_1LB1RG_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17632_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LC1LA_1LF1RE_1RB1LG_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_0RC1RA_1RF1LE_1LB1RG_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17632_06 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0RD_1RC1LC_0LF1LG_1LD0LE_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RE0LD_1LC1RC_0RF1RG_1RD0RE_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17632_07 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1RB_0LE0RG_0RB0LC_0RA1LD_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RF1LB_0RE0LG_0LB0RC_0LA1RD_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17632_08 : ~halts (TM_from_str "1RB---_1LC0RD_0RB0LD_1LE1LA_0LF0LG_0RG1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LB0RD_1RE1RA_0RF0RG_0LG1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17632_09 : ~halts (TM_from_str "1RB---_1LC0RD_0RE0LD_0LC1LG_0LF0LF_1RA0RC_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LE0RD_0RC1RG_0RF0RF_1LA0LC_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17632_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1RB_1RC1LG_1LF0LE_1LA1LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RE1LB_1LC1RG_1RF0RE_1RA1RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17632_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RD_1LE1RE_0LC0LG_1RE0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RF0LD_1RE1LE_0RC0RG_1LE0RE_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17632_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LF1LD_0RE1RB_0LA1LC_0RG1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RF1RD_0LE1LB_0RA1RC_0LG1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17632_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0RC_1LA1LG_1LF1RB_1LD0LF_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RD0LC_1RA1RG_1RF1LB_1RD0RF_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat E D F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17632_14 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_0LE0LG_1RF1RF_1RB0RB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_0RE0RG_1LF1LF_1LB0LB_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
