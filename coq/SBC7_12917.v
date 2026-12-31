(* SBC7_12917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_00 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RE0RG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_01 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RE1RG_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_02 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LG_0LE0LE_1RB1LF_0LB1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RG_0RE0RE_1LB1RF_0RB1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12917_04 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1LA_0LE1LF_0LC0RF_1RG0LE_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1LD1RA_0RE1RF_0RC0LF_1LG0RE_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_05 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1LA_0RG0LE_0LF0RF_1RD1LC_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0RD1RA_0LG0RE_0RF0LF_1LD1RC_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12917_06 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1LF_1RG1LE_0LF0RD_0LC0LG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1RF_1LG1RE_0RF0LD_0RC0RG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12917_07 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1RE0LB_1LB0LG_1LE0RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1LE0RB_1RB0RG_1RE0LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=011 *)
Lemma sbc7_12917_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1RE0RE_1LB0LG_1LE0RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1LE0LE_1RB0RG_1RE0LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_09 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RG_0RB0LE_1LB0RF_0LD0LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LG_0LB0RE_1RB0LF_0RD0RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_10 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE0LF_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_11 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1LB0RE_0RC1LB_1RD1RA_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_12 : ~halts (TM_from_str "1RB---_1RC0LG_1LC0LD_1RF1LE_0LB1LA_0RE0LG_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RC0RD_1LF1RE_0RB1RA_0LE0RG_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_13 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0LD0LE_1RB1LF_0LB1LA_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0RD0RE_1LB1RF_0RB1RA_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12917_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_0RF0LE_1RD1LF_0LB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_0LF0RE_1LD1RF_0RB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
