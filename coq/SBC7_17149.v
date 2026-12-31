(* SBC7_17149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17149_00 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RE0RD_1LB---_0LF0RA_0LG0RC_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17149_01 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LA0RD_1LC0LE_1LF1RA_0LD0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17149_02 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RA0LD_1LA0LF_1RF---_0RA1RG_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17149_03 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RA0LD_1LA0LF_1RF0LC_0RA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17149_04 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RA0LD_1LA0LF_1RF0RA_1LB0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17149_05 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RB0LD_1LC1RD_1RF---_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17149_06 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RD0LD_1LA0RE_1RC1RB_---1LG_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17149_07 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RD0LD_1LA0RE_1RC1RB_---1LG_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17149_08 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RD1LB_0RE1RF_---1LC_0RA0RG_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17149_09 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0LF0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0RF0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17149_10 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RE1LD_1LE---_0RA1LG_0RB0LE_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LE_1LE1RD_1RE---_0LA1RG_0LB0RE_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17149_11 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RG0LD_1LA0LF_1RF1RB_0RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17149_12 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RG0LD_1LA0LF_1RF1RE_0RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17149_13 : ~halts (TM_from_str "1RB1RF_0LC1RF_---1LD_0LE1LB_1LF0RF_0RG0LC_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17149_14 : ~halts (TM_from_str "1RB1RF_0LC1RF_---1LD_1RE1LG_1RA1LE_0RG0RA_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
