(* SBC7_15175.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15175) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15175_00 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RG0LD_1LE0LD_1RF0LD_---0RA_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15175_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1RA1LE_0LF0LB_0RG1RF_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15175_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LA1RD_0RE0LC_0LF1RA_0RB1LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15175_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LA1RD_0RE0RE_0LF1RA_0RB1LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15175_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LB1RD_1RA0LE_1LF1RE_1RC0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_15175_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LB_1LF1LD_0RB1RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_15175_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LB_1LF1LE_0RB1RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_15175_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LB_1RF0LF_0RB0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15175_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LB_1RF1LF_0RB0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15175_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0RD_1RF0RB_1LA0LA_0LG1RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15175_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_0LE0LB_1RF0RB_0RA0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15175_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_0LE0LB_1RF0RB_0RA0RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15175_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_0LE0LB_1RF0RB_0RA1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15175_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_0LE0LB_1RF0RB_0RA1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=101 *)
Lemma sbc7_15175_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1LE1LD_1LB0LF_1RA0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_0RF0RD_1RE1RD_1RB0RF_1LA0LF_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E B [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;0;1] [1;1;1;1] 15000%N. Qed.
