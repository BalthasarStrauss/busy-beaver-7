(* SBC7_12958.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12958) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12958_00 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0LA_1LD0LE_0LF0LG_1LA0RA_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0LD0RA_1RD0RE_0RF0RG_1RA0LA_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12958_01 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1LA_0LB1LF_0RF0RB_1RG0LC_1RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12958_02 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12958_03 : ~halts (TM_from_str "1RB---_0RC1RF_1LC1RD_0RE0LD_1LF0RB_0LG0RA_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12958_04 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_1RE1RA_1LC1LB_1LF0RG_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12958_05 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1LC_0RF0LG_1LC1LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12958_06 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_0LE0LC_0RA1LF_1LB0RA_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12958_07 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12958_08 : ~halts (TM_from_str "1RB---_1LB0LC_0RD0LE_1LE1LG_0LF0RG_1RC1LD_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0LD0RE_1RE1RG_0RF0LG_1LC1RD_1LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12958_09 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LG_1RE0LA_1LB0RF_0RE0LG_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD0RG_1LE0RA_1RB0LF_0LE0RG_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12958_10 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LD_0RE0LA_0LA1RF_0RG1RG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12958_11 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LF_0RE0RG_0LA1RC_0RE0LG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12958_12 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1RD1LC_0RG1LB_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12958_13 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1RD1LC_0RG1LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12958_14 : ~halts (TM_from_str "1RB---_1LB0RC_0LD0RC_1RE1LG_0RF0LC_1LC0RC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
