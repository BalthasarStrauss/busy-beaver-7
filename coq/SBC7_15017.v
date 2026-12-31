(* SBC7_15017.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15017) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15017_00 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0RB1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15017_01 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15017_02 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15017_03 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0RD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15017_04 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0RD1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15017_05 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0RD1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15017_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LB1RC_0LE1LD_1RE1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15017_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LB1RC_0LE1LD_1RE1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15017_08 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LD0LB_0RE0RG_1RF0RC_0LA1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15017_09 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LF0RD_0RF0LE_0LC---_1RG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0RF0LD_0LF0RE_0RC---_1LG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15017_10 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LF1RB_0RF0LE_0LF---_1RG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0RF1LB_0LF0RE_0RF---_1LG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15017_11 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RB1LC_1LE0RE_1RA0LB_0RG---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0LB1RC_1RE0LE_1LA0RB_0LG---_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15017_12 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RB1LC_1LE0RG_1RA0LB_0RG---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0LB1RC_1RE0LG_1LA0RB_0LG---_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15017_13 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RB1LC_1LE0RG_1RA0LB_0RG---_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0LB1RC_1RE0LG_1LA0RB_0LG---_1LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15017_14 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LA0RC_0LE1LD_1RE1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
