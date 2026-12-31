(* SBC7_17177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17177_00 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0RD_0RF0LE_1LF---_1LC1RG_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17177_01 : ~halts (TM_from_str "1RB1RF_1LC---_1RA1LD_0LE1RF_1LC0RD_0RA1RG_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_17177_02 : ~halts (TM_from_str "1RB1RF_1LC---_1RD1LC_0RG0LE_0LC1LF_0LE1LG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LD1RC_0LG0RE_0RC1RF_0RE1RG_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C F [1] [1] [0;0;1] [1] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17177_03 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1LE1LB_0RA0RG_1RE0RC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1RE1RB_0LA0LG_1LE0LC_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0;0] [1;1;1;0;0] [0;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17177_04 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1LE1LB_0RA0RG_1RE1LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1RE1RB_0LA0LG_1LE1RE_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0;0] [1;1;1;0;0] [0;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17177_05 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LF0LD_1RE1LG_1RB0RA_0RD---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17177_06 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LF0LD_1RE1LG_1RB0RE_0RD---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17177_07 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LG0LD_0RE0LB_1RA0LF_0RD---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17177_08 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LG0LD_0RE0LB_1RA0RE_0RD---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17177_09 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LA0RD_0RB1RE_0RC1RG_0RB0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17177_10 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LA0RD_0RB1RE_0RC1RG_0RB0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17177_11 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE1RD_0RE1RE_1LA0RG_0RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17177_12 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE1RD_0RG1RE_1LA---_0RC0LF_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17177_13 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LG0LD_0RE0LB_1RA0RE_0RD---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17177_14 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LG1RD_0RG1RE_0LF---_0RC0LF_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
