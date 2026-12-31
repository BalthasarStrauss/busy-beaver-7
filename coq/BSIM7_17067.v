(* BSIM7_17067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44410444282421 ops=21462933 p=12 *)
Lemma bsim_17067_00 : halts (TM_from_str "1RB1LF_1RC0RA_0RD---_1LE0RE_1LE1RF_1LG0LF_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21462949). vm_cast_no_check (eq_refl (Some true)). Qed.
