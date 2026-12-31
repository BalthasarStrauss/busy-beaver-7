(* SBC7_18691.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18691) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18691_00 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA0RC_1LA1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18691_01 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA0RC_1LA1LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18691_02 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LC0RC_1LA1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18691_03 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1LE_1LB0RG_0LA---_1LA0RB_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18691_04 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1RA_1RE0RG_1LC---_1LA1LF_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18691_05 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1RA_1RE0RG_1LC---_1LA1LF_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18691_06 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1RA_1RE0RG_1LF---_1LA1LF_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18691_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RD_1RE0LC_1RC0RG_0RD1LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18691_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RD_1RE1RG_1RC0RB_1LA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18691_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LD_1RE0LE_0LF0RB_1RG0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1RD_1LE0RE_0RF0LB_1LG0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18691_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD---_1RE0LE_0LA1RF_1LD0RG_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18691_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD0RG_0LE0LC_1RG0LF_1LD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18691_12 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD0LF_1RE1LG_1LA0RC_1LA1LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18691_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD0RF_1LE1RB_1LC0LF_1RG1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18691_14 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1RA_0LE0LB_0RA1LE_1LG---_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
