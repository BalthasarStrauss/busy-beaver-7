(* SBC7_13608.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13608) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13608_00 : ~halts (TM_from_str "1RB0LD_0LC0RC_0LF1RD_0RE0LF_1LA0RG_1RE0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13608_01 : ~halts (TM_from_str "1RB0LD_0LC0RC_0LF1RD_0RE0RB_1LA1RG_1RE0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13608_02 : ~halts (TM_from_str "1RB0LD_0LC0RC_0LF1RD_0RE0RB_1LA1RG_1RE0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13608_03 : ~halts (TM_from_str "1RB0LD_0LC0RC_0RD1RD_0RE0LB_1LF1RG_0LA---_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13608_04 : ~halts (TM_from_str "1RB0LD_0LC0RC_0RE1RD_0RE0LC_1LF1RG_0LA---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13608_05 : ~halts (TM_from_str "1RB0LD_0LC0RC_0RE1RD_0RE0LC_1LF1RG_0LA---_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13608_06 : ~halts (TM_from_str "1RB0LD_0LC0RC_1LF1RD_0RE0RB_1LA0RG_0LD1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13608_07 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RE0LD_1LA0LD_1RF0RG_1LA0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13608_08 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RE1RD_1LA1LB_1RG0RF_0RB1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13608_09 : ~halts (TM_from_str "1RB0LD_0LC0RD_---1LA_1LE1RG_1LF0LE_1RB1RC_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_---1RA_1RE1LG_1RF0RE_1LB1LC_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13608_10 : ~halts (TM_from_str "1RB0LD_0LC0RD_---1RD_0RE0RG_1LF1RA_0LA1RG_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13608_11 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LA1RD_0RE0LC_1LC1RF_0RG---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13608_12 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LA1RD_0RE0LF_1LC1RA_0RG1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13608_13 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LE1LA_1RE0RF_1RA0RG_1LB---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13608_14 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LE1LA_1RE0RF_1RA0RG_1LB---_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
