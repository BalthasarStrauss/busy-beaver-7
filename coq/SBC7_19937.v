(* SBC7_19937.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19937) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19937_00 : ~halts (TM_from_str "1RB1LG_0LC0RA_0LE1RD_1LE0LG_1RB0LF_1LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LA_0RE1LD_1RE0RG_1LB0RF_1RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19937_01 : ~halts (TM_from_str "1RB1LG_0LC0RA_0LF0RD_0RE---_1LB1LA_1LA0LC_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LA_0RF0LD_0LE---_1RB1RA_1RA0RC_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19937_02 : ~halts (TM_from_str "1RB1LG_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19937_03 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_1LE0RC_1LA1LB_0RA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LF1RD_1RE0LC_1RA1RB_0LA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19937_04 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_1RC1LE_1LA1LB_0RA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LF1RD_1LC1RE_1RA1RB_0LA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19937_05 : ~halts (TM_from_str "1RB1LG_0LC0RC_0RE0LD_1RE1LD_0RF0RA_1LG1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_19937_06 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RF0LD_1LE1LG_1LC0LB_1LC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LC_1LF0RD_1RE1RG_1RC0RB_1RC0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19937_07 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_1RF0LF_0LF0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_1LF0RF_0RF0LA_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19937_08 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_1RF0LF_1LG0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_1LF0RF_1RG0LA_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19937_09 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RD0LD_0RE1RF_1LB1RC_0LA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19937_10 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA0RD_1LE---_0LF1RA_0RG1LB_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19937_11 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RG0RD_1RE---_1RF0RE_1LA1RC_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19937_12 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LF_1RF---_0LG1RB_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19937_13 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB1RA_0RF0LB_1RD---_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D B [1] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19937_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD0LC_1LA0LA_1RF1LA_1LC0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD0RC_1RA0RA_1LF1RA_1RC0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
