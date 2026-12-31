(* SBC7_13309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13309_00 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LA0RE_1RF1RD_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_01 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LF0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13309_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0RB0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13309_03 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0RB0RE_1RF1LD_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0RE0RE_1LD1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_05 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0RE0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0RE0RE_1RF0LD_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0RE0RE_1RF1LC_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_08 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0RE0RE_1RF1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0RE0RE_1RF1RA_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_10 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0RE0RE_1RF1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_1LA0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_12 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_1LF0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_1LG0RE_1RF1LC_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13309_14 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_1LG0RE_1RF1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
