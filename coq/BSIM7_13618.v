(* BSIM7_13618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93747223123004 ops=21431951 p=12 *)
Lemma bsim_13618_00 : halts (TM_from_str "1RB0RA_1LC0LD_1LA1LC_---0LE_0LF1RB_0LG1LD_1RG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21431967). vm_cast_no_check (eq_refl (Some true)). Qed.
