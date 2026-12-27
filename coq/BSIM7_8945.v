(* BSIM7_8945.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128245089468 ops=41155652 p=12 *)
Lemma bsim_8945_00 : halts (TM_from_str "1RB0RA_1LC1RD_0LG1LD_1LE0LA_0RF1LC_1RB1RF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41155668). vm_cast_no_check (eq_refl (Some true)). Qed.
