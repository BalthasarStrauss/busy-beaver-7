(* SBC7_14512.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14512) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14512_00 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LB_0RF0RE_1RB---_0RG0LB_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14512_01 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LB_0RF0RE_1RB---_0RG0LG_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14512_02 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LB_0RF0RE_1RB---_1RG0LB_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14512_03 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LB_0RF1RE_0LA---_0RG0LB_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14512_04 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LB_0RF1RE_0LA---_0RG0LG_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14512_05 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LB_0RF1RE_0LA---_1RG0LB_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14512_06 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RA1LD_0LE0RC_1LC1RF_0RG---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14512_07 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RA1LD_0LE0RC_1LC1RF_0RG---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14512_08 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD0LC_1RE0LE_0RA0LF_0RG1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14512_09 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD0LC_1RE0LE_0RA0LF_0RG1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14512_10 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD0LC_1RE0LE_0RA0LF_0RG1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14512_11 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE0LD_1LC1RG_0RA0RF_1RG---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14512_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE1RD_1RC0LD_0RA0RF_1RG---_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14512_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_0RD1RC_1LE1RB_0LF---_1RG0LG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14512_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_0RE0LF_0LA1LA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_0LE0RF_0RA1RA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
