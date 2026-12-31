(* SBC7_15210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15210_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_1LE1LC_1RE1RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15210_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA1LD_0LE1LD_1LA0LB_0LA---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1LA1RD_0RE1RD_1RA0RB_0RA---_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15210_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA1RD_0LE1LD_1LA0LB_0LA---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1LA1LD_0RE1RD_1RA0RB_0RA---_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15210_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_0LE1LG_1LA0LB_1RC0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15210_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1RE1LG_1LE1LA_1RC0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15210_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RC1RD_0RA0LE_0LB1RE_1LD0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15210_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LD_0LE0RF_1LA0LF_1RC0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15210_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0LC1RB_1RA1RD_0RC0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15210_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0LC1RB_1RA1RD_0RC1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15210_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0RE0LD_1RD0LB_0RA1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15210_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0RE1LF_---0LB_0RA0LF_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15210_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0RE1LF_---0LB_0RA0LF_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15210_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_1RC0LB_0LA0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15210_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_1RC0LB_0LE0RA_0RD0RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15210_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_1RC0LB_0LE0RA_0RD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
