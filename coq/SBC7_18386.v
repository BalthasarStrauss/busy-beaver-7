(* SBC7_18386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_18386_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LE0LB_1RF1RE_0RA0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_18386_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LE0LB_1RF1RE_0RA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_18386_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LE0LB_1RF1RE_0RA1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18386_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LF_1LA0RB_1RA0RG_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18386_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LF_1LA0RD_1RA0RG_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18386_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LF_1LA0RF_1RA0RG_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18386_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RB0LB_1RF1RD_0RA0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18386_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RB0LB_1RF1RD_0RA0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18386_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RB0LG_1RF1RD_0RA0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18386_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RB0LG_1RF1RD_0RA0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18386_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RB1RB_1RF1RA_1RC0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18386_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RB1RB_1RF1RA_1RG0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_18386_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_1LE0LB_1RF1RE_0RA1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18386_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_0LB1RA_1RF0LB_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18386_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_0LB1RA_1RF0RF_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
