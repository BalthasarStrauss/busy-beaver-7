(* SBC7_13685.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13685) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13685_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RG_1LA1RF_1RD---_1LA0RC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13685_01 : ~halts (TM_from_str "1RB0LD_0RC1RF_0LD0RE_1RE1LG_0RF---_1LG1RB_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13685_02 : ~halts (TM_from_str "1RB0LD_0RC1RF_0LD1RA_0RE1LD_1LF1RF_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13685_03 : ~halts (TM_from_str "1RB0LD_0RC1RF_0LD1RA_0RE1LF_1LF0RG_0LA1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13685_04 : ~halts (TM_from_str "1RB0LD_0RC1RF_0LD1RA_0RE1LG_1LF0RG_0LA---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13685_05 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LB1RD_0RE0LG_1LF1RA_0LA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13685_06 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LB1RD_0RE0LG_1LF1RA_0LA---_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13685_07 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LB1RD_0RE1LF_1LF1RA_0LA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13685_08 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LB1RD_0RE1LG_1LF1RA_0LA---_0LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13685_09 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC0LA_0LE1RC_1LA1LF_0LG---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC0RA_0RE1LC_1RA1RF_0RG---_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13685_10 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC0LA_1LE1RC_1LF---_1LA1LG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC0RA_1RE1LC_1RF---_1RA1RG_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13685_11 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RA_1LB1LE_0LD1LB_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13685_12 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RA_1LF1LE_0LD1LB_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13685_13 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RA_1LF1LE_0LD1LF_0RC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13685_14 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RA_1RA1LE_0LD1LB_0LG0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
