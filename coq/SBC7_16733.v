(* SBC7_16733.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16733) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16733_00 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA0LC_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16733_01 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA0LC_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16733_02 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA0LF_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16733_03 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA0RC_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16733_04 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA0RD_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16733_05 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA0RF_0RA1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16733_06 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA1LA_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16733_07 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA1LC_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16733_08 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA1LE_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16733_09 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA1LF_0RA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16733_10 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA1RC_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16733_11 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA1RD_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16733_12 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA1RE_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16733_13 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LF_1LE0RG_1LA---_0LB0LC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16733_14 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LF_1LE0RG_1LA---_0RD0LC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
