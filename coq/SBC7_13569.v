(* SBC7_13569.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13569) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13569_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LC0RA_0RG---_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13569_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LC0RA_0RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13569_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LE0RA_0RG---_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13569_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LE1LF_0RC0RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13569_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LF0RA_0RE1RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13569_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LF0RA_0RE1RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_13569_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE1LC_---0LF_1LA1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE1RC_---0RF_1RA1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13569_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RF1RE_0RA1LE_0RG1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13569_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RE_0RF0LC_1LA1RG_0RB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13569_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RE_0RF0LC_1LA1RG_0RB0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13569_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RG_0RB0LE_0LC1LA_0LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13569_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LB_1LE0LD_0LA1RG_0RE0RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RB_1RE0RD_0RA1LG_0LE0LF_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [0;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13569_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_---0LE_1LF1LB_0RE0LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [0] [1;0] [0] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13569_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RD_0RF1RE_1RG1LA_0RB0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13569_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RD_0RF1RE_1RG1LA_0RB0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
