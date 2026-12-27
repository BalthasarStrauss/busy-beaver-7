(* BSIM7_7783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214750592537267 ops=30452309 p=10 *)
Lemma bsim_7783_00 : halts (TM_from_str "1RB0RA_0RC0RE_1RD0RF_1LE0LD_1RC0LD_1RA1RG_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30452325). vm_cast_no_check (eq_refl (Some true)). Qed.
