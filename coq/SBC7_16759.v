(* SBC7_16759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16759_00 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RG0LD_0RG0RE_0LF---_1RC0LC_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_01 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LD0RD_1RE0LF_1RC0RG_0LA1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_02 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RD0LC_1LE1RF_1LC1RB_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_03 : ~halts (TM_from_str "1RB1RC_1LA0RE_0LB1LD_0RC0LD_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16759_04 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RA1RD_1RE---_1LF0LC_1RE1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_0LA1LD_1LE---_1RF0RC_1LE1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_05 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RB1LD_1LA0LD_1RF---_1RG0RC_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_06 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RD0LC_1LB0RF_1RG1RC_0RE0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_07 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RD0LC_1LB0RF_1RG1RC_0RE1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_08 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RD0LC_1LB0RF_1RG1RC_0RE1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_09 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RF0LD_0RE0LD_1LB1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_10 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RF0LD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16759_11 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RF0LD_1LA1LD_---1RC_1RA0RG_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16759_12 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RG0LD_1LA1LD_---1LF_0RA1LG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16759_13 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LA1LD_0RD0LC_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16759_14 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LA1LD_0RD0LC_1RF0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
