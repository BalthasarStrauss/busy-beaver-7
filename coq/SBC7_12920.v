(* SBC7_12920.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12920) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12920_00 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_1RE0LG_1LC0RA_0RE0LF_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12920_01 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RF_1RE0LF_1LD0RA_0RG1RC_0LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12920_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LB0LD_1RB0LC_0RG0RC_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12920_03 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB0RD_0LE0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB0LD_0RE0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12920_04 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB0RF_0RC0RA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB0LF_0LC0LA_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12920_05 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LG_1LA1RE_1LF0LF_1LC1LE_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RG_1RA1LE_1RF0RF_1RC1RE_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12920_06 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_0LE1RD_1LE0LF_1LB1LC_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12920_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_0LF1LE_0LC0LD_0RA---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_0RF1RE_0RC0RD_0LA---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12920_08 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LC_0RE1RF_0LF1RG_1LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12920_09 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LC_1RE1RC_1LF0RA_1RF0LG_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12920_10 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LG_1RE0LF_1LF0RA_1LD0LF_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12920_11 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1LF1LF_0LC0LG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1RF1RF_0RC0RG_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12920_12 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1LG1LF_1RB0RG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1RG1RF_1LB0LG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12920_13 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1RD1LF_0LC0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1LD1RF_0RC0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12920_14 : ~halts (TM_from_str "1RB---_1RC1LC_0LD0RC_1RF1LE_0LF1LA_0RG0LC_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0RD0LC_1LF1RE_0RF1RA_0LG0RC_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
