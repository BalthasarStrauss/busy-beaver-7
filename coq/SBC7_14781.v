(* SBC7_14781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14781_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_1RA0LE_0RA0LC_1RG0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14781_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_1RA0LE_0RG0LC_0RG0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14781_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_1RA0LE_0RG0LC_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14781_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_0RE1RG_0LB0RA_0LA0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14781_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_0RE1RG_0LB0RA_0LA1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14781_05 : ~halts (TM_from_str "1RB0RD_1LC1RG_---0LD_1LE1RB_1RE1RF_1RB1LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14781_06 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LA1RD_0LE0RE_0LF1RA_0RB1LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14781_07 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF---_1LG---_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF---_1RG---_0LB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14781_08 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF1RD_1LG---_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF1LD_1RG---_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14781_09 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE0LD_0LE1RF_1RA1LC_0RB---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_14781_10 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE1RA_1LC0RC_0RF0LF_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_14781_11 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE1RA_1LC0RC_0RF0LF_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_14781_12 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE1RA_1LC0RC_0RF0LF_1RA0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14781_13 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LG0RA_0RE---_1LD1LF_0RB1LC_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14781_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LG0RA_0RE---_1LF1RG_0RB1LC_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
