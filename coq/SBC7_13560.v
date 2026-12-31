(* SBC7_13560.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13560) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13560_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RE_1RF0LC_1LD1RG_1RA0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13560_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RF_1LA1RE_0LF---_0RG1RD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13560_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RG_0RF1LE_1LC1LD_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1LG_0LF1RE_1RC1RD_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13560_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD1LF_1LE1RA_0RC---_0LG0RB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13560_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD1LF_1LE1RA_0RC---_0LG0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13560_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE0RG_1RF1RG_1RA0RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13560_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RC_1RF0RG_1RA1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13560_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RC_1RF0RG_1RA1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13560_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RC_1RF1RG_1RA1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13560_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RG_1RF0RE_1RA1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13560_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0RD_0LB1RG_1LF---_1RD0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13560_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RE_1RF0RD_1RD1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_13560_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD---_1RG1LA_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13560_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA1RE_0LF0RG_1RG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_13560_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA1RF_1RC---_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;1] 15000%N. Qed.
