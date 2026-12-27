(* BSIM7_7065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27731604836078 ops=36899543 p=9 *)
Lemma bsim_7065_00 : halts (TM_from_str "1RB1LG_1LC0RD_1LD1LA_1LE0LD_1RF0LC_0RA0RE_0RC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36899559). vm_cast_no_check (eq_refl (Some true)). Qed.
