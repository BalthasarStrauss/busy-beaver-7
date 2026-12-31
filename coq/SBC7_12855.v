(* SBC7_12855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12855_00 : ~halts (TM_from_str "1RB---_1LC1RF_0RA0LD_1LE---_1RB0LG_0LG1LE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LA0RD_1RE---_1LB0RG_0RG1RE_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LA0RD_0RE1LD_0RC1RE_0LG0LB_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12855_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0LD_1LC0RG_1LA1RC_1RG1RD_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_12855_03 : ~halts (TM_from_str "1RB---_1LC1RF_1LE1LD_0LC0LG_1LA0RE_1LD0RD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RE1RD_0RC0RG_1RA0LE_1RD0LD_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12855_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LC1RB_1RA0LF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12855_05 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LC1RB_1RA1RD_0RC0LG_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_06 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LB_1RF0LF_0RB1RA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LC_1RF0LF_0RB0LF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LC_1RF0LF_0RB1RA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_09 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LD_1RF0LF_0RB0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_10 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB1LC_1RF0LF_0RB1RC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_11 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB1RC_1RF0LF_0RB0LA_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_12 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB1RE_1RF0LF_0RB0LD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_13 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0LD1RC_1RD1LC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12855_14 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_0RB0LD_0RF1RD_1RD0LF_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
